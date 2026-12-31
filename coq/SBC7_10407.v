(* SBC7_10407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10407_00 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LG0LD_1LA---_1LF0RA_1RB1RE_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RG0RD_1RA---_1RF0LA_1LB1LE_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10407_01 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LG0LD_1LA---_1LF0RA_1RE1RE_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RG0RD_1RA---_1RF0LA_1LE1LE_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10407_02 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LG0LD_1LA---_1LF0RA_1RF1RE_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RG0RD_1RA---_1RF0LA_1LF1LE_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10407_03 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LG0LD_1LA1LF_1LD0RA_---1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RG0RD_1RA1RF_1RD0LA_---1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10407_04 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LG0LD_1LA1RF_1LD0RA_---0RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RG0RD_1RA1LF_1RD0LA_---0LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10407_05 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LG0LD_1LA1RF_1LD0RA_---1LB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RG0RD_1RA1LF_1RD0LA_---1RB_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10407_06 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RE0LD_1RA1LC_1RF0LG_0RD0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10407_07 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RG0LD_1LA---_1LF0RB_1RB1LF_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10407_08 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0LD_0LE0RF_1LA0RD_1LE1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_---0RD_0RE0LF_1RA0LD_1RE1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10407_09 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_10407_10 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LA0RD_---1LE_1LA0RE_0RB1LE_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E E (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10407_11 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LA0RD_1LF0LE_1RF---_0RB0LC_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0RA0LD_1RF0RE_1LF---_0LB0RC_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10407_12 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LA0RD_1RE0LD_0LB---_0RB0LC_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0RA0LD_1LE0RD_0RB---_0LB0RC_0RF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10407_13 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LA0RD_1RF0LE_1RF---_0RB0LC_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0RA0LD_1LF0RE_1LF---_0LB0RC_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10407_14 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LA0RD_1RF0LE_1RF---_0RB0LC_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0RA0LD_1LF0RE_1LF---_0LB0RC_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
