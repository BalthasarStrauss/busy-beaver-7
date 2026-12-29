(* SBC7_2292.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2292) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2292_00 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LG1LD_1LA---_1LD1RF_1LG0RF_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0RG1RD_1RA---_1RD1LF_1RG0LF_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2292_01 : ~halts (TM_from_str "1RB0LC_1LC1LE_0RB0RD_1RF0LB_1LD---_1RG1RA_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0LB0LD_1LF0RB_1RD---_1LG1LA_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2292_02 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LD0LD_1RA0LE_1LG0RF_1RA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RD0RD_1LA0RE_1RG0LF_1LA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2292_03 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LD0LD_1RA0LF_1RA0RE_1LG0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RD0RD_1LA0RF_1LA0LE_1RG0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2292_04 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LD0LD_1RA0LF_1RA0RE_1LG0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RD0RD_1LA0RF_1LA0LE_1RG0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2292_05 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LE0LD_1RA0LF_1RA0RE_1LG0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RE0RD_1LA0RF_1LA0LE_1RG0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2292_06 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LE0LD_1RA0LF_1RA0RE_1LG0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RE0RD_1LA0RF_1LA0LE_1RG0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2292_07 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LE0LD_1RA0LF_1RA0RE_1LG1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RE0RD_1LA0RF_1LA0LE_1RG1LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_2292_08 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LE0RD_0LG0RC_0LF0RA_0LG---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RE0LD_0RG0LC_0RF0LA_0RG---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2292_09 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LF0LD_1RA0LE_1LG0RF_1RA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1RF0RD_1LA0RE_1RG0LF_1LA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2292_10 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RF1LD_1LE---_0LF1RF_0LB0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1LF1RD_1RE---_0RF1LF_0RB0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_2292_11 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LA0LD_1RE1LA_1RB---_1RG0RF_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2292_12 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LD0LD_1RE0LA_1RB1RG_1RD0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_2292_13 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LD0RD_0RF0LE_1LB---_1RG0RF_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RD0LD_0LF0RE_1RB---_1LG0LF_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_2292_14 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LD0RD_1LA0LE_1LB---_1RG0RF_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RD0LD_1RA0RE_1RB---_1LG0LF_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.
