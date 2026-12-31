(* SBC7_19921.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19921) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA0RG_0LB1LC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA0LG_0RB1RC_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA0RG_0LB1LC_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA0LG_0RB1RC_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA0RG_0RG1LC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA0LG_0LG1RC_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA1RC_0LB1LA_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA1LC_0RB1RA_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_04 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA1RC_0LB1LA_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA1LC_0RB1RA_1RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA1RC_0LB1LC_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA1LC_0RB1RC_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA1RC_0LB1LC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA1LC_0RB1RC_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA1RC_0LB1LC_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA1LC_0RB1RC_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_08 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA1RC_0LB1LC_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA1LC_0RB1RC_1RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_09 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA1RC_0RG1LC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA1LC_0LG1RC_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_10 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE1RG_0LA1RC_0LB1LA_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE1LG_0RA1LC_0RB1RA_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE1RG_0LA1RC_0LB1LA_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE1LG_0RA1LC_0RB1RA_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_19921_12 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0LD_1RE1LG_0LA0RA_1LD---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0RD_1LE1RG_0RA0LA_1RD---_0RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0LG_1LE0RF_0LA1LC_0LB1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0RG_1RE0LF_0RA1RC_0RB1RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19921_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RD_1LE0RF_0LA1LC_0LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LD_1RE0LF_0RA1RC_0RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
