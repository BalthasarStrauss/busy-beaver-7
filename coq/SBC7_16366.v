(* SBC7_16366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16366_00 : ~halts (TM_from_str "1RB1LF_0LC1RC_0LA1RD_0RE0LG_1LC1RB_0LD0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LC_0RA1LD_0LE0RG_1RC1LB_0RD0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16366_01 : ~halts (TM_from_str "1RB1LF_0LC1RC_0LA1RD_0RE0LG_1LC1RB_0LD0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LC_0RA1LD_0LE0RG_1RC1LB_0RD0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16366_02 : ~halts (TM_from_str "1RB1LF_0LC1RC_0LA1RD_0RE0LG_1LC1RB_0LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LC_0RA1LD_0LE0RG_1RC1LB_0RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_16366_03 : ~halts (TM_from_str "1RB1LF_0LC1RC_0RE0RD_1LA0RA_1LD0RG_0RF0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16366_04 : ~halts (TM_from_str "1RB1LF_0LC1RD_---0LD_1RE0RA_1LA0LB_0LG0LA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LD_---0RD_1LE0LA_1RA0RB_0RG0RA_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16366_05 : ~halts (TM_from_str "1RB1LF_0LC1RD_---0LD_1RE1RF_1LA0LB_0LG0LA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LD_---0RD_1LE1LF_1RA0RB_0RG0RA_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16366_06 : ~halts (TM_from_str "1RB1LF_0LC1RD_0LA1RD_0RE0LC_1LC0RC_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LD_0RA1LD_0LE0RC_1RC0LC_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_16366_07 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA0LD_0RE0RG_1RC0LB_1LD---_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D C [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16366_08 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA0RB_1RE0RG_1RB0LF_1RC0LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16366_09 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LE1RD_0RC1RE_0LA---_0LG0RB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LD_1RE1LD_0LC1LE_0RA---_0RG0LB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16366_10 : ~halts (TM_from_str "1RB1LF_0LC1RE_0LD0LC_1LA0RG_0RF---_1LG0RD_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_0RD0RC_1RA0LG_0LF---_1RG0LD_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16366_11 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RD1RC_1LE1RB_0LA---_0LG0RC_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_0LD1LC_1RE1LB_0RA---_0RG0LC_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16366_12 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RD1RC_1LE1RB_0LA---_0LG0RC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_0LD1LC_1RE1LB_0RA---_0RG0LC_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16366_13 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RD1RC_1LE1RB_0LA---_0LG0RD_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_0LD1LC_1RE1LB_0RA---_0RG0LD_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16366_14 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA0LD_0RB0RG_1RD---_0RC1LF_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
