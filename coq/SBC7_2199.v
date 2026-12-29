(* SBC7_2199.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2199) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2199_00 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD0LE_1RE1LB_0RF---_1LC0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0RD0RE_1LE1RB_0LF---_1RC0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2199_01 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD1RE_1RE1LF_0RF0LB_1LC0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2199_02 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD1RF_0RE0LB_1RF---_1LD0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0RD1LF_0LE0RB_1LF---_1RD0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2199_03 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD1RF_1RE0LB_1RF---_1LD0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0RD1LF_1LE0RB_1LF---_1RD0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2199_04 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RD---_0RE0LF_1LF1RD_0LB1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0LD---_0LE0RF_1RF1LD_0RB1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2199_05 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RD---_0RE0LF_1LF1RD_0LB1RB_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0LD---_0LE0RF_1RF1LD_0RB1LB_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2199_06 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RD---_0RE0LF_1LF1RD_0LB1RB_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0LD---_0LE0RF_1RF1LD_0RB1LB_0RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2199_07 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RD---_0RE0LF_1LF1RD_0LB1RB_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0LD---_0LE0RF_1RF1LD_0RB1LB_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111110 d1=111111 d1a=1111 *)
Lemma sbc7_2199_08 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RD---_1RE0LD_1LB0RF_1LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0LD---_1LE0RD_1RB0LF_1RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2199_09 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RD0LB_1RE---_1LB0RF_1RC0LG_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0LD0RB_1LE---_1RB0LF_1LC0RG_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_2199_10 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD---_1LE1LB_1RE0RF_1RB1RG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_1RD---_1RE1RB_1LE0LF_1LB1LG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=001110 d1a=- *)
Lemma sbc7_2199_11 : ~halts (TM_from_str "1RB0LC_1LA1LG_1RC1LD_1LB0RE_1RF1LE_---0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2199_12 : ~halts (TM_from_str "1RB0LC_1LA1LG_1RD---_0LE1RB_0LB0RF_0RG0LD_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_1LD---_0RE1LB_0RB0LF_0LG0RD_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2199_13 : ~halts (TM_from_str "1RB0LC_1LA1LG_1RD1LC_1RE1LA_---1RF_1RA0RG_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2199_14 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1RG_1RE1LA_1RG0RF_1RC---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
