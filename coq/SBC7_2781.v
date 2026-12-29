(* SBC7_2781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2781_00 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LG1LD_1LA1LF_0LF1RE_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_0RG1RD_1RA1RF_0RF1LE_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2781_01 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RE0LD_0RC1LA_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_0LE0RD_0LC1RA_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2781_02 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RE0RD_0RC1LA_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_0LE0LD_0LC1RA_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2781_03 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RE1RD_0RC1LA_1LF1LD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_0LE1LD_0LC1RA_1RF1RD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2781_04 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RE1RD_0RC1LA_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_0LE1LD_0LC1RA_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2781_05 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LD0RD_0LF0RE_1RC0RB_1LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1RD0LD_0RF0LE_1LC0LB_1RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2781_06 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RA1LD_1LE1LF_0LC0RE_0LB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LA1RD_1RE1RF_0RC0LE_0RB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2781_07 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RB1LD_1LA1LG_0LF1RE_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LB1RD_1RA1RG_0RF1LE_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2781_08 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RB1LD_1LA1LG_0LF1RE_---0RC_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LB1RD_1RA1RG_0RF1LE_---0LC_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2781_09 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RB1LD_1LE---_0LF1RF_0LB0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LB1RD_1RE---_0RF1LF_0RB0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2781_10 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RE1LD_1LA1LG_0LF1RE_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LE1RD_1RA1RG_0RF1LE_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2781_11 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RE1LD_1LB1LF_---0RF_1RA0LG_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LE1RD_1RB1RF_---0LF_1LA0RG_0LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2781_12 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RF1LD_1LA1LG_0LF1RE_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LF1RD_1RA1RG_0RF1LE_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2781_13 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RF1LD_1LE---_0LF1RF_0LB0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LF1RD_1RE---_0RF1LF_0RB0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2781_14 : ~halts (TM_from_str "1RB0LD_1LC1LF_0LF0RA_0LE0RF_0LF---_1RG1LB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0RF0LA_0RE0LF_0RF---_1LG1RB_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
