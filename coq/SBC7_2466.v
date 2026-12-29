(* SBC7_2466.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2466) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_00 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_01 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_02 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_03 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_04 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_05 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_06 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_07 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_08 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_09 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_10 : ~halts (TM_from_str "1RB0LD_0LB1LC_1RD0LA_1LC0RE_1RF0LD_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2466_11 : ~halts (TM_from_str "1RB0LD_0LB1LC_1RD0LA_1LC0RE_1RF1RC_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2466_12 : ~halts (TM_from_str "1RB0LD_0LB1RC_0LA1RA_1RE1LC_0RF---_0RG0RE_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2466_13 : ~halts (TM_from_str "1RB0LD_0LB1RC_0RD---_1LE0RA_1LF1LF_0LG0RA_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2466_14 : ~halts (TM_from_str "1RB0LD_0LB1RC_0RD---_1LE1RF_0LF0RA_0RG1LE_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
