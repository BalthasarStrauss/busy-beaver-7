(* SBC7_15183.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15183) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15183_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0RE1RA_0RF0LE_0LB0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15183_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0RE1RA_0RF0LE_0LB0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15183_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0RE1RF_0RF0LE_0LB0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15183_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0RE1RG_0RF0LB_0LB0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15183_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_1RD0LE_0RF1LC_0LB0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15183_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1RB_0RF0LG_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15183_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1RB_0RF0LG_1RA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15183_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RB0LG_1RA0RB_1RA1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15183_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RD0LB_1LA---_1RA0LB_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15183_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RD0LB_1LA---_1RA1LD_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15183_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1LE0RC_1RB0RA_1RE---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RE0RD_1RE0LC_1LB0LA_1LE---_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15183_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1LE1RB_1RB0RA_1RE---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RE0RD_1RE1LB_1LB0LA_1LE---_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15183_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1RC0LG_1RA0RB_1RA1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15183_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0RD_1RA0LC_1RF0RB_0LF1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RE0LD_1LA0RC_1LF0LB_0RF1RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15183_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0RD_1RA0LC_1RF0RB_1LF1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RE0LD_1LA0RC_1LF0LB_1RF1RD_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
