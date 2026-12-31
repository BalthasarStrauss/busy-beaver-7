(* SBC7_15922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15922_00 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RG_0LA1RB_1RA1LF_0LB---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LG_0RA1LB_1LA1RF_0RB---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15922_01 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RG_0LA1RB_1RA1LF_0LB---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LG_0RA1LB_1LA1RF_0RB---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15922_02 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1LF_0LA0RB_0LA1RG_0RE---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15922_03 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1LG_0LA0RB_0RF1RF_0RD1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15922_04 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA1RF_0LA0RD_0LB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15922_05 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0RA1RE_0LA0RF_0LD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15922_06 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0RA1RE_0LA0RF_0RE1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15922_07 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0RA1RE_0LA0RF_1RB1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15922_08 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0RA1RF_0LA0RD_0LB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15922_09 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0RA1RF_0LA0RD_0LB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15922_10 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0RA1RF_0LA0RD_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15922_11 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0LG1RE_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15922_12 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RE0LG_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15922_13 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA---_0LA0RB_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15922_14 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RF_0LA0RB_0LA0RB_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
