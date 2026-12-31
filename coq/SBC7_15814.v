(* SBC7_15814.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15814) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15814_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RE_0RE1RC_0RG0LC_1RC---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15814_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RE_0RE1RC_0RG0LC_1RC---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15814_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RE_0RE1RC_0RG0LC_1RC---_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15814_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RE_0RE1RC_0RG0LC_1RC---_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15814_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RG_0RG1RE_1LD0RB_0LE---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_15814_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RG_1RE0LE_1LC0LA_0LB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LG_1LE0RE_1RC0RA_0RB0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15814_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LC0LE_0RF---_0RG1LF_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RC0RE_0LF---_0LG1RF_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15814_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_0LF0RD_0RG---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_0RF0LD_0LG---_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15814_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_0LF0RD_0RG---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_0RF0LD_0LG---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15814_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_0LG0RD_0RF0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_0RG0LD_0LF0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15814_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_1LF0RD_0RG---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_1RF0LD_0LG---_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15814_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_1LF0RD_0RG---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_1RF0LD_0LG---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15814_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_1LF0RD_1RF0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_1RF0LD_1LF0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15814_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_1LG0RD_0LG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_1RG0LD_0RG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15814_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_1LC0LA_0LF0RD_0RA0RG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_1RC0RA_0RF0LD_0LA0LG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
