(* SBC7_11074.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11074) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11074_00 : ~halts (TM_from_str "1RB1RC_1LA1LC_1RF1LD_0LE1RD_0LC0RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11074_01 : ~halts (TM_from_str "1RB1RC_1LA1LC_1RF1LD_0LE1RD_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11074_02 : ~halts (TM_from_str "1RB1RC_1LA1LC_1RF1LD_0LE1RE_0LC0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11074_03 : ~halts (TM_from_str "1RB1RC_1LA1LC_1RF1LD_0LE1RE_0LC0RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11074_04 : ~halts (TM_from_str "1RB1RC_1LA1LC_1RF1LD_0LE1RE_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11074_05 : ~halts (TM_from_str "1RB1RC_1LA1LC_1RG1LD_0LC1RE_---0RF_0LD0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_11074_06 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LF0LE_1LB0LG_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RF0RE_1RB0RG_1LD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_11074_07 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LF0LE_1LB1LG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RF0RE_1RB1RG_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_11074_08 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LF0LE_1LB1LG_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RF0RE_1RB1RG_1LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_11074_09 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LF0LE_1LB1RG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RF0RE_1RB1LG_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11074_10 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LF1LE_1LB1LG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RF1RE_1RB1RG_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11074_11 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LF1LE_1LB1RG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RF1RE_1RB1LG_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11074_12 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LG1LF_0LE0RB_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RG1RF_0RE0LB_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11074_13 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LG1LF_0LE0RB_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RG1RF_0RE0LB_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11074_14 : ~halts (TM_from_str "1RB1RC_1LA1LD_---1RD_1LE0RA_1LG1LF_0LE0RB_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_---1LD_1RE0LA_1RG1RF_0RE0LB_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [1;1;1] 15000%N. Qed.
