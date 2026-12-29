(* SBC7_6652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6652_00 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0RD_1RA0LE_1LF0LC_1LD0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LE0LD_1LA0RE_1RF0RC_1RD0RF_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6652_01 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0RD_1RA0LE_1LF0RD_1LD0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LE0LD_1LA0RE_1RF0LD_1RD0RF_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6652_02 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0RD_1RA0LE_1LF1RG_1LD0LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LE0LD_1LA0RE_1RF1LG_1RD0RF_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_6652_03 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0RD_1RA1LE_0LF0LC_1LD1LF_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LE0LD_1LA1RE_0RF0RC_1RD1RF_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6652_04 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0RD_1RA1LE_0LF0LC_1LD1RC_1RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6652_05 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0RD_1RA1LE_0LF0LF_1LD1RC_1RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_6652_06 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0RD_1RA1LE_0LF1RG_1LD1LF_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LE0LD_1LA1RE_0RF1LG_1RD1RF_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6652_07 : ~halts (TM_from_str "1RB0RG_1LC---_0RE1LD_1RE0LG_1RF0RE_1RA0RA_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6652_08 : ~halts (TM_from_str "1RB0RG_1LC---_0RF0LD_0LE1RA_1RF1LG_1LD1LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LF0RD_0RE1LA_1LF1RG_1RD1RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6652_09 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0LC_1RE1LC_0LG0RF_1RC1RA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_6652_10 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0RD_1RA1LE_0LF0LC_1LD1LC_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD0LD_1LA1RE_0RF0RC_1RD1RC_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_6652_11 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0RD_1RA1LE_0LF0LC_1LD1LF_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD0LD_1LA1RE_0RF0RC_1RD1RF_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_6652_12 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0RD_1RA1LE_0LF0RE_1LD1LC_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD0LD_1LA1RE_0RF0LE_1RD1RC_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_6652_13 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0RD_1RA1LE_0LF0RE_1LD1LF_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD0LD_1LA1RE_0RF0LE_1RD1RF_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_6652_14 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0RD_1RA1LE_0LF1RG_1LD1LC_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD0LD_1LA1RE_0RF1LG_1RD1RC_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.
