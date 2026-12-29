(* SBC7_275.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 275) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_275_00 : ~halts (TM_from_str "1RB---_0LC0RD_1RE1LD_0LB0RE_1RF1LA_0RG1LC_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_275_01 : ~halts (TM_from_str "1RB---_0LC0RE_---1LD_1RB0LE_1LF1RG_1LD0LA_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_---1RD_1LB0RE_1RF1LG_1RD0RA_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_275_02 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LB_1LC0RC_1RB1LG_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RB_1RC0LC_1LB1RG_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_275_03 : ~halts (TM_from_str "1RB---_0LC0RE_0LG1LD_1LA0LB_1LF0RF_0LG0RD_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RG1RD_1RA0RB_1RF0LF_0RG0LD_0LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_275_04 : ~halts (TM_from_str "1RB---_0LC0RE_0RD1LB_1RB0LE_1LF1RG_1LD0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LD1RB_1LB0RE_1RF1LG_1RD0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_275_05 : ~halts (TM_from_str "1RB---_0LC0RE_1LA1LD_1LB0LE_1RF1RB_1LG0RE_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RA1RD_1RB0RE_1LF1LB_1RG0LE_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_275_06 : ~halts (TM_from_str "1RB---_0LC0RE_1LA1LD_1LB0LE_1RF1RB_1LG0RE_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RA1RD_1RB0RE_1LF1LB_1RG0LE_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_275_07 : ~halts (TM_from_str "1RB---_0LC0RE_1LA1LD_1LB0LE_1RF1RB_1LG1LE_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RA1RD_1RB0RE_1LF1LB_1RG1RE_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_275_08 : ~halts (TM_from_str "1RB---_0LC0RE_1LB0RD_1LE0LA_1RF0LD_1LG0RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RB0LD_1RE0RA_1LF0RD_1RG0LE_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=101011 d1a=101 *)
Lemma sbc7_275_09 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_0LE1LF_1RF1RA_1RG1RC_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_275_10 : ~halts (TM_from_str "1RB---_0LC0RE_1LE1LD_0LE0RB_1RF0LB_0RG1RA_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RE1RD_0RE0LB_1LF0RB_0LG1LA_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_275_11 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0LD_1LE1LE_1RF0LB_1LC0RG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1LE0RD_1RE1RE_1LF0RB_1RC0LG_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_275_12 : ~halts (TM_from_str "1RB---_0LC0RE_1RG0LD_1LE1LE_1RF0LB_1LC0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1LG0RD_1RE1RE_1LF0RB_1RC0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_275_13 : ~halts (TM_from_str "1RB---_0LC0RF_0LF0RD_0RE0LB_1LC1LF_1RD1LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RF0LD_0LE0RB_1RC1RF_1LD1RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_275_14 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_0LE0LB_1LA0RE_1LC0RE_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_0RE0RB_1RA0LE_1RC0LE_0LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
