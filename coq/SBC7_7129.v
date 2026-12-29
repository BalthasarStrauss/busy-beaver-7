(* SBC7_7129.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7129) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7129_00 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1LA_---1RE_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7129_01 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1RA_---1RE_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7129_02 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LF0RD_0RA1LE_0LC1RC_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RE_0RF0LD_0LA1RE_0RC1LC_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7129_03 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LF0RD_0RA1LE_0LC1RC_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RE_0RF0LD_0LA1RE_0RC1LC_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7129_04 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG0LD_0RE---_0LF1RF_0LC0RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RE_1RG0RD_0LE---_0RF1LF_0RC0LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7129_05 : ~halts (TM_from_str "1RB1LA_1LC1LF_---0LD_1LE0RA_1LF0LG_1RB1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_---0RD_1RE0LA_1RF0RG_1LB1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7129_06 : ~halts (TM_from_str "1RB1LA_1LC1LF_---0LD_1LE0RA_1LF0LG_1RD0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_---0RD_1RE0LA_1RF0RG_1LD0LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7129_07 : ~halts (TM_from_str "1RB1LA_1LC1LF_---0LD_1LE0RA_1LF0LG_1RF1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_---0RD_1RE0LA_1RF0RG_1LF1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7129_08 : ~halts (TM_from_str "1RB1LA_1LC1LF_---0LD_1LE0RA_1LF0LG_1RG1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_---0RD_1RE0LA_1RF0RG_1LG1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7129_09 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE0LD_0LC---_0RA1LF_0LG1RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_1RE0RD_0RC---_0LA1RF_0RG1LG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7129_10 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE0LD_0LC---_1RB0RG_0LE1RE_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_1RE0RD_0RC---_1LB0LG_0RE1LE_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7129_11 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE0LD_0LC0RE_0RA1LG_---1RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_1RE0RD_0RC0LE_0LA1RG_---1LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7129_12 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RE1LD_0LB0LF_1LB0RA_1LC0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_1LE1RD_0RB0RF_1RB0LA_1RC0LG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7129_13 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RF0LD_1LE0RA_1LC0LG_---1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_1LF0RD_1RE0LA_1RC0RG_---1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7129_14 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RF0LD_1LE0RA_1LC0LG_---1RD_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_1LF0RD_1RE0LA_1RC0RG_---1LD_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
