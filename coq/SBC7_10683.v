(* SBC7_10683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10683_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_---0LD_1LE1LE_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_---0RD_1RE1RE_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10683_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_---0LD_1RE0LG_1RB0RE_1LB1RD_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_10683_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_0LE0LE_1LF1LG_1RE1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_---1RD_0RE0RE_1RF1RG_1LE1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;1;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_10683_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_0LE0RC_1LF1LG_1RE1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_---1RD_0RE0LC_1RF1RG_1LE1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_10683_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE0LE_1LF1LG_1RE1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_---1RD_1RE0RE_1RF1RG_1LE1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10683_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE0RC_1RB1LG_0RA1RF_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_---1RD_1RE0LC_1LB1RG_0LA1LF_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10683_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE1LA_1RB1LG_0RA1RF_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_---1RD_1RE1RA_1LB1RG_0LA1LF_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10683_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE1LE_1RB1LG_0RA1RF_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_---1RD_1RE1RE_1LB1RG_0LA1LF_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10683_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE1RG_1RA1LE_0RE1RB_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10683_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE1RG_1RA1LE_1RE1RB_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_10683_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1RC0LE_1LF1LG_1RE1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_---1RD_1LC0RE_1RF1RG_1LE1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;1;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10683_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1RE0LG_1RA1RF_0RE0LB_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10683_12 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1RE1LG_1RA1RF_0RE0LB_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10683_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1RE1RG_1RA1LE_0RD1RB_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10683_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1RE1RG_1RA1LE_0RE1RB_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
