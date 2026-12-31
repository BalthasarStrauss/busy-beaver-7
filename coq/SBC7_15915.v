(* SBC7_15915.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15915) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15915_00 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RF_0LA0RG_1RE1LB_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15915_01 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RF_0RA---_0LF0LD_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_15915_02 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD---_0RE1RE_0LF0RE_1LG0RA_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD---_0LE1LE_0RF0LE_1RG0LA_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15915_03 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD---_1LA1RE_0LF0RE_0LG0RA_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD---_1RA1LE_0RF0LE_0RG0LA_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_15915_04 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD---_1LD1RE_0LF0RE_1LG0RA_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD---_1RD1LE_0RF0LE_1RG0LA_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15915_05 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1RF_1RE1RA_0LA1LE_0RG1RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15915_06 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1RF_1RE1RE_0LA1LE_0RG1RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15915_07 : ~halts (TM_from_str "1RB1LE_0RC0LB_0LD1RF_1LE0LD_0LA1LB_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15915_08 : ~halts (TM_from_str "1RB1LE_0RC0LB_0LD1RG_1LE0RB_0LA1RF_0RB0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15915_09 : ~halts (TM_from_str "1RB1LE_0RC0LB_0RD0RB_1LE1RA_0LF0LG_0LA0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15915_10 : ~halts (TM_from_str "1RB1LE_0RC0LB_0RD0RB_1LE1RA_0LF0LG_0LA0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=101 *)
Lemma sbc7_15915_11 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0LB_0RA0LG_0LF0RE_1RG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0RB_0LA0RG_0RF0LE_1LG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15915_12 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RD_0LA0RB_1LF---_1RF0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LD_0RA0LB_1RF---_1LF0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15915_13 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RD_0LA1LB_0LF1RD_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LD_0RA1RB_0RF1LD_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15915_14 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RG_0LA0LG_0LF---_1LC1RC_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LG_0RA0RG_0RF---_1RC1LC_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
