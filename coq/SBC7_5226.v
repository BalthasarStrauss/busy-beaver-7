(* SBC7_5226.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5226) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_00 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE0RG_1LD0RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE0LG_1RD0LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_01 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC0LA_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC0RA_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_02 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC0LD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC0RD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5226_03 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC0LF_0LG---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC0RF_0RG---_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5226_04 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC0LF_0LG---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC0RF_0RG---_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_05 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC0RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC0LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_06 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC0RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC0LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_07 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC1LA_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC1RA_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_08 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC1LE_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC1RE_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_09 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC1RB_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC1LB_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_10 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LA_0RC1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RA_0LC1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5226_11 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_0RE1LE_0RC0RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_0LE1RE_0LC0LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5226_12 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_1RE0RG_0RC---_0LG1LC_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_1LE0LG_0LC---_0RG1RC_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5226_13 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LG1LD_1RE---_0RC0LF_0LG0RD_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RG1RD_1LE---_0LC0RF_0RG0LD_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5226_14 : ~halts (TM_from_str "1RB0RC_1LA1LD_0LB0LC_0LA0RE_1LB1RF_1RG0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_0RB0RC_0RA0LE_1RB1LF_1LG0RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
