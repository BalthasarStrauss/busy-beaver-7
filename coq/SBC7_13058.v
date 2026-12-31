(* SBC7_13058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13058_00 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1RG_0RC---_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13058_01 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1LF_0RD1RD_0RG---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13058_02 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13058_03 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD1RE_0LE0RG_1LA1LF_0LA---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13058_04 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD1RE_1LE---_0RG1RB_0LA1LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_13058_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_0LD1RC_1LE0RA_0LA0LF_1LA---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_0RD1LC_1RE0LA_0RA0RF_1RA---_0LD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13058_06 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RE_0LA0LE_1RF0RC_1RA1RC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13058_07 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_0RF0LA_1LA0RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13058_08 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_0RF1RD_0LA0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13058_09 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_0RF1RD_1LA0RB_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13058_10 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_1RF0RD_0LE0RG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13058_11 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_1RF0RD_0RC0RF_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13058_12 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_1RF0RD_0RC0RF_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13058_13 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_1RF0RD_0RC0RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13058_14 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_1RF0RD_0RC0RG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
