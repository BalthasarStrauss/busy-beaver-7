(* SBC7_20215.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20215) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_20215_00 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD0RG_1LE0RF_1LF---_0LA0RB_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20215_01 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_0RD1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_0LD1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20215_02 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_0RG1LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_0LG1RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20215_03 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1LB1LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1RB1RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20215_04 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1RB1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1LB1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20215_05 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF---_1RG1LC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF---_1LG1RC_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20215_06 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RB_0LF1LB_0RB1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LB_0RF1RB_0LB1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20215_07 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RD_0LA1RF_0LE1LC_0RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LD_0RA1LF_0RE1RC_0LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20215_08 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0RG_1LA0RE_---0LF_0LD1LC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0LG_1RA0LE_---0RF_0RD1RC_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20215_09 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA---_0LE0LF_0RC1LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20215_10 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA---_0LE0LF_0RC1LD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20215_11 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA0LF_0LD---_0RC1LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20215_12 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RA_0LA0LF_0LD---_0RC1LD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20215_13 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD0LF_1RE0RG_0RF1LB_1LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20215_14 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD0LF_1RE0RG_1LC0RC_0LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
