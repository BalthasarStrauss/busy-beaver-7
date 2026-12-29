(* SBC7_3841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3841_00 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RA1LD_0LE1LC_1LB---_0RG0RE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_3841_01 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LA0RD_1RE---_0RC0RA_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3841_02 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LF0RD_1RE0LC_1LA0RA_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LF_1RF0LD_1LE0RC_1RA0LA_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3841_03 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RA1LD_0RE0LA_0RG1LB_1RE0RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3841_04 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RC0RD_0RE0RG_1RF1RC_1LA0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3841_05 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RC0RD_0RE0RG_1RF1RC_1LA0LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3841_06 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RD0LD_0LE0RF_1LA1RE_0RG1RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3841_07 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RE0LD_0RB1LG_1LA0RD_1RD0LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3841_08 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RE0RD_0LB0RG_1LA---_1RG0LC_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3841_09 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RE1LD_1LB1RE_0RD1LA_0RE0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LF_1LE1RD_1RB1LE_0LD1RA_0LE0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3841_10 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RE1LD_1LE1RF_0RA1LF_0LC0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LF_1LE1RD_1RE1LF_0LA1RF_0RC0RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3841_11 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RF1LD_1LE0RB_0LC1RA_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LF_1LF1RD_1RE0LB_0RC1LA_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3841_12 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RG0LD_1LE0RC_1LA1LD_---0RB_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3841_13 : ~halts (TM_from_str "1RB0LF_0LC1RG_---1RD_0LE0RB_1LA0RF_1LD0RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3841_14 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LA0RD_1RE0LC_1LA1RB_1LD---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_0RA0LD_1LE0RC_1RA1LB_1RD---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
