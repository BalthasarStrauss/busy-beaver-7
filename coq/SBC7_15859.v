(* SBC7_15859.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15859) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15859_00 : ~halts (TM_from_str "1RB1LE_0LC1RF_0LF1LD_0LE0RB_1LB1RC_1RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15859_01 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE0LF_1LB---_0RG0RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15859_02 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15859_03 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=011011 d1a=011 *)
Lemma sbc7_15859_04 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LA0RD_1RC0LG_0LF0LD_0RB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1RA0LD_1LC0RG_0RF0RD_0LB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A E [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15859_05 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RA1LD_0LE0RB_1LB0RC_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15859_06 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RA1LD_0LE0RB_1LB0RD_0RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15859_07 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RA1LD_0LE0RB_1LB1LB_0RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15859_08 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD1LB_0RE1LF_1RA1RC_---0RG_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15859_09 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RE1LD_1LB0RB_0RD0LG_0LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LE1RD_1RB0LB_0LD0RG_0RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15859_10 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA---_0LF0RB_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA---_0RF0LB_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15859_11 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA---_1RA0LF_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA---_1LA0RF_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15859_12 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LA1RD_0RE0LF_1LC0RC_0RB1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LG_0RA1LD_0LE0RF_1RC0LC_0LB1RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15859_13 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LA1RD_1RE---_0LF0RG_1LA1RF_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15859_14 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LA1RD_1RE---_1LA0RF_0RC0LE_0RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
