(* SBC7_15831.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15831) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15831_00 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_0LE0LE_1LC0RA_1RD0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15831_01 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_0LG0LE_1LC0RA_1RD0RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15831_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_1LG0LE_1LC0RA_1RD0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15831_03 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_1LG0LE_1LC0RA_1RD0RE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15831_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_1RD0LE_1LC0RG_0RA0RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15831_05 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_1RD0LE_1LC0RG_0RA0RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15831_06 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_1RG0LE_1LC0RA_1RD0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15831_07 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD0LG_1LE1LB_0LB0RC_0LA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_0LD0RG_1RE1RB_0RB0LC_0RA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15831_08 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0LE_0LC0LA_1LG1RB_0LF0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0RE_0RC0RA_1RG1LB_0RF0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15831_09 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0LE_0LF0LA_0RE1RB_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0RE_0RF0RA_0LE1LB_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15831_10 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RE_0RE1RC_0RG0LC_0LG---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15831_11 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RE_0RE1RC_0RG0LC_0LG---_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15831_12 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0LE1LD_1LA0LC_0LC0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LG_0RE1RD_1RA0RC_0RC0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15831_13 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0RG1RE_0LC0RB_0LA---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15831_14 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0RG1RE_1LD0RB_0LA---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
