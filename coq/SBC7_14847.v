(* SBC7_14847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_00 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA0RD_0LF---_1RE1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA0LD_0RF---_1LE1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_01 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA0RD_0LF---_1RE1LG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA0LD_0RF---_1LE1RG_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_02 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_03 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1RD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1LD_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_04 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RE1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LE1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_05 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1LG0RE_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1RG0LE_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_06 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1LG0RE_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1RG0LE_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_07 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1LG1LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1RG1RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_08 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1LG1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1RG1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_09 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1LG1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1RG1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_10 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1LG1LG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1RG1RG_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_11 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1LG1RD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1RG1LD_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_12 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_13 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF0LG_1RG1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF0RG_1LG1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14847_14 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF1LG_1RE1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF1RG_1LE1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
