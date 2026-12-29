(* SBC7_6651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6651_00 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RG1LD_0LF0RE_0RA1RF_0LC0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6651_01 : ~halts (TM_from_str "1RB0RG_1LC---_---0LD_1RE0LA_0RF1LA_0LA1RD_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6651_02 : ~halts (TM_from_str "1RB0RG_1LC---_0LA0LD_1RE0LA_0RF1LA_0LA1RD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6651_03 : ~halts (TM_from_str "1RB0RG_1LC---_0LC0RD_1RA0LE_1LF0RD_1LD0LF_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RC0LD_1LA0RE_1RF0LD_1RD0RF_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6651_04 : ~halts (TM_from_str "1RB0RG_1LC---_0LC0RD_1RA0LE_1LF1RC_1LD0LF_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RC0LD_1LA0RE_1RF1LC_1RD0RF_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6651_05 : ~halts (TM_from_str "1RB0RG_1LC---_0LE0LD_0RB0LB_1RF1LG_0RA1LA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RE0RD_0LB0RB_1LF1RG_0LA1RA_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6651_06 : ~halts (TM_from_str "1RB0RG_1LC---_0LE0LD_1RE0LA_0RF1LA_0LA1RD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6651_07 : ~halts (TM_from_str "1RB0RG_1LC---_0LE0RD_1RA0LE_1LF0RD_1LD0LF_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RE0LD_1LA0RE_1RF0LD_1RD0RF_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6651_08 : ~halts (TM_from_str "1RB0RG_1LC---_0LF1RD_1LF0RE_1RC0RB_0LA0RG_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6651_09 : ~halts (TM_from_str "1RB0RG_1LC---_0RA1LD_1LE1LG_0LF1LE_1RC0LD_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LA1RD_1RE1RG_0RF1RE_1LC0RD_0LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6651_10 : ~halts (TM_from_str "1RB0RG_1LC---_0RC1LD_1RE0LG_1RF0RE_1RA0RA_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6651_11 : ~halts (TM_from_str "1RB0RG_1LC---_0RD0LD_1RE0LA_0RF1LA_0LA1RD_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6651_12 : ~halts (TM_from_str "1RB0RG_1LC---_0RD0LD_1RE0LA_0RF1LA_1LC1RD_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6651_13 : ~halts (TM_from_str "1RB0RG_1LC---_0RD0LD_1RE0LA_0RF1LA_1LC1RD_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6651_14 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1LD_1LE1RA_1LF1LG_1LC0LE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LD1RD_1RE1LA_1RF1RG_1RC0RE_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
