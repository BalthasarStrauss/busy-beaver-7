(* SBC7_17238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17238_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_1RB0RF_0LD---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17238_01 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_1RB1RF_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17238_02 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LE1RD_1LE1RF_1RD0LC_1RB---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17238_03 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_0RD0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17238_04 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17238_05 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0RC_1LE0RA_1LA0LF_0LE---_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1LD0LC_1RE0LA_1RA0RF_0RE---_0RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17238_06 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD1RC_1RE0LF_1LD1RB_0LC1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17238_07 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RE0LD_1LA---_0RF0LB_1LG0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LB_0LE0RD_1RA---_0LF0RB_1RG0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_17238_08 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RF0LD_1LE0RE_1LB1RC_1RA---_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_17238_09 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RF0LD_1LE0RE_1LB1RC_1RA---_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17238_10 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RE1RD_0RE0LC_1LF1RA_0LA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17238_11 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RE1RD_1RE0LF_1LD0RA_1LD1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17238_12 : ~halts (TM_from_str "1RB1RG_0LC0RC_1LD1RC_1RE0LB_0LE0RF_0RA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17238_13 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RF0LD_1LE1LF_1LC0LB_1LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LC_1LF0RD_1RE1RF_1RC0RB_1RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17238_14 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RF0LD_1LE1RG_1LC0LB_1LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LC_1LF0RD_1RE1LG_1RC0RB_1RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
