(* SBC7_229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_229_00 : ~halts (TM_from_str "1RB---_0LC0LE_1RF0LD_1LE0RG_1LB0RG_0RE0LB_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF0RD_1RE0LG_1RB0LG_0LE0RB_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_229_01 : ~halts (TM_from_str "1RB---_0LC0LE_1RF0RD_1LA---_0RA1LB_0RG0RF_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_229_02 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_0RB1RF_1RD1LB_1RG1RA_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_229_03 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG1LG_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG1RG_0LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_229_04 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1RF_0LB0LA_0RG1LF_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1LF_0RB0RA_0LG1RF_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_229_05 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1RF_0LB0LA_0RG1LF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1LF_0RB0RA_0LG1RF_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_229_06 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1RF_0LB0LA_0RG1LG_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1LF_0RB0RA_0LG1RG_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_229_07 : ~halts (TM_from_str "1RB---_0LC0LF_0LD1LB_0RE1RD_1LF0RG_1RC0LA_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RD1RB_0LE1LD_1RF0LG_1LC0RA_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_229_08 : ~halts (TM_from_str "1RB---_0LC0LF_0LD1LB_0RE1RD_1LF0RG_1RC0LA_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RD1RB_0LE1LD_1RF0LG_1LC0RA_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_229_09 : ~halts (TM_from_str "1RB---_0LC0LF_0LG0RD_1RE1LB_1RF0RD_1LD0LF_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RG0LD_1LE1RB_1LF0LD_1RD0RF_1LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_229_10 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1LB_0RE0RG_1LC0RF_1RD0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RD1RB_0LE0LG_1RC0LF_1LD0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_229_11 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1LD_1RE0LB_1RG0RF_0RE0LA_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_229_12 : ~halts (TM_from_str "1RB---_0LC0LF_1LG0LD_0LE0RA_1RF1LB_0RG0RE_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RG0RD_0RE0LA_1LF1RB_0LG0LE_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_229_13 : ~halts (TM_from_str "1RB---_0LC0LF_1RA0LD_1LE0RD_0LC1LB_1LC0RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LA0RD_1RE0LD_0RC1RB_1RC0LG_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_229_14 : ~halts (TM_from_str "1RB---_0LC0LF_1RD0LD_0RE1LA_1LB1RF_0RG0LC_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
