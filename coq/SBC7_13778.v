(* SBC7_13778.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13778) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_13778_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LF_1LF0LE_0RD---_1LC0LB_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RF_1RF0RE_0LD---_1RC0RB_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13778_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RD_1RB1LE_0LF0RB_1LA0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13778_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RE_1LE1RD_0RB0RF_0LE0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13778_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RE_1LE1RD_0RB0RF_1RC0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13778_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_0LE1RD_1RA1LF_0RB0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13778_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_0LE1RD_1RA1LF_0RB0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13778_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_1LF0LE_0LF---_0RG0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13778_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_1LF0LE_0RB---_0RG0LC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_13778_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LC1LA_1LE0RA_0RE0LF_0LB---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RC1RA_1RE0LA_0LE0RF_0RB---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [0;1;0] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13778_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD---_1LE1LD_1RF0LF_0LD1LG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD---_1RE1RD_1LF0RF_0RD1RG_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13778_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0LF_0LE1LA_0RA0LC_---1RB_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0RF_0RE1RA_0LA0RC_---1LB_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13778_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0LG_0LE0RA_1RF0RC_0LF1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0RG_0RE0LA_1LF0LC_0RF1RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13778_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RA_0RF0LE_1LD0LC_0LE1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13778_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RA_1RE0LD_0LF0RA_0LC0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13778_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_1LF1LE_0RC1LF_1LA0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_1RF1RE_0LC1RF_1RA0LA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
