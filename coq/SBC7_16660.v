(* SBC7_16660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_00 : ~halts (TM_from_str "1RB1RC_0LA0LA_0RD0LC_1LE1RF_1LA0RG_0RE1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_01 : ~halts (TM_from_str "1RB1RC_0LA0LA_0RD0LC_1LE1RF_1LA0RG_0RE1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_02 : ~halts (TM_from_str "1RB1RC_0LA0LA_0RD0LC_1LE1RF_1LA0RG_0RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_03 : ~halts (TM_from_str "1RB1RC_0LA0LA_0RD0LC_1LE1RF_1LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16660_04 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD---_1LF0RE_1RD0RG_1LB1LD_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0RD---_1RF0LE_1LD0LG_1RB1RD_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16660_05 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD---_1LF0RE_1RD0RG_1LB1LD_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0RD---_1RF0LE_1LD0LG_1RB1RD_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_06 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD---_1RG1LE_1LF0RF_0LD1RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0RD---_1LG1RE_1RF0LF_0RD1LG_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_07 : ~halts (TM_from_str "1RB1RC_0LA0LC_0RD0LE_1LE0RE_0LF0LG_0RB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0LD0RE_1RE0LE_0RF0RG_0LB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_08 : ~halts (TM_from_str "1RB1RC_0LA0LC_0RD0LE_1LE0RE_0LF0LG_1RB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0LD0RE_1RE0LE_0RF0RG_1LB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_09 : ~halts (TM_from_str "1RB1RC_0LA0LC_0RD0LE_1LE0RE_0LF0LG_1RB1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0LD0RE_1RE0LE_0RF0RG_1LB1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16660_10 : ~halts (TM_from_str "1RB1RC_0LA0LC_0RD0RF_1LE1RB_0LF0LG_0RB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0LD0LF_1RE1LB_0RF0RG_0LB1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_11 : ~halts (TM_from_str "1RB1RC_0LA0LC_1LD1RF_1RE0LC_0LC0RA_0RG---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_12 : ~halts (TM_from_str "1RB1RC_0LA0LC_1LD1RF_1RE0LC_0LC0RA_0RG---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16660_13 : ~halts (TM_from_str "1RB1RC_0LA0LC_1LD1RF_1RE0LC_1LF0RA_0RG---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16660_14 : ~halts (TM_from_str "1RB1RC_0LA0LC_1RD1LG_1LE0RF_---0LD_1LA0RB_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_1LD1RG_1RE0LF_---0RD_1RA0LB_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
