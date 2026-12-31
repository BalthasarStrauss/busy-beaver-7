(* SBC7_14862.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14862) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_00 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD0RD_1LA1RE_0LC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD0LD_1RA1LE_0RC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_01 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD0RG_1LA1RE_---0LF_1LC0LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD0LG_1RA1LE_---0RF_1RC0RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14862_02 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1RA_0LE1LC_0LF0LD_1LB1LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD1LA_0RE1RC_0RF0RD_1RB1RG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_03 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1RF_1LA0RE_---0LC_0RG1RD_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14862_04 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1RF_1LA0RE_0RC0LC_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14862_05 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1RF_1LA0RE_0RC0LC_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14862_06 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1RF_1LA0RE_0RC0LC_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_07 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1RF_1LA1LG_0RC0LC_0RD1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_08 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1RF_1LA1LG_0RC0LC_0RD1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_09 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1RG_1LA0RE_0RC0LF_1LD---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_10 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD1RA_0RE---_1LF0RB_0LG0LA_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_11 : ~halts (TM_from_str "1RB0RE_0RC0RC_1RD1RA_1LC---_1LF0RB_0LG0LA_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14862_12 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD---_1LE0LD_1RG1LF_1RA0LD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_13 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA0RE_1LC0RF_0RD0LD_0LA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14862_14 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA0RE_1LC1RF_0RD0LD_0RC1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
