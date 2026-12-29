(* SBC7_5201.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5201) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5201_00 : ~halts (TM_from_str "1RB0RC_1LA0LA_0RE1RD_1RE0LE_0RF0LG_1LG1RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5201_01 : ~halts (TM_from_str "1RB0RC_1LA0LA_1RF0RD_0RE1LA_1LF1RG_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5201_02 : ~halts (TM_from_str "1RB0RC_1LA0LC_---1LD_0LE1LD_1RE1RF_1RB0RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5201_03 : ~halts (TM_from_str "1RB0RC_1LA0LC_---1RD_0RE1RD_1LE1LF_1LA0LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_---1LD_0LE1LD_1RE1RF_1RA0RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5201_04 : ~halts (TM_from_str "1RB0RC_1LA0LC_0LD1LC_1RE1RF_1RD---_0RB0RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5201_05 : ~halts (TM_from_str "1RB0RC_1LA0LC_0LD1LC_1RE1RF_1RD---_1RB0RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5201_06 : ~halts (TM_from_str "1RB0RC_1LA0LC_0LF1LD_0RE---_1LF0RF_0LG0RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_0RF1RD_0LE---_1RF0LF_0RG0LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5201_07 : ~halts (TM_from_str "1RB0RC_1LA0LC_0RD1RC_1LD1LE_1LA0LF_0LB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_0LD1LC_1RD1RE_1RA0RF_0RB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5201_08 : ~halts (TM_from_str "1RB0RC_1LA0LC_0RD1RC_1LE1LF_1LD---_1LA0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RC_0LD1LC_1RE1RF_1RD---_1RA0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5201_09 : ~halts (TM_from_str "1RB0RC_1LA0LC_1LF1RD_1RE---_1RF0RC_0LG0RF_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5201_10 : ~halts (TM_from_str "1RB0RC_1LA0LD_---1LA_0LF1LE_1RF1LB_1RA1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5201_11 : ~halts (TM_from_str "1RB0RC_1LA0LD_---1LA_0RF1LE_1RF1LB_1RA1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5201_12 : ~halts (TM_from_str "1RB0RC_1LA0LD_---1LA_1RF1LE_1RF1LB_1RA1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5201_13 : ~halts (TM_from_str "1RB0RC_1LA0LD_---1LD_0LE0RE_1RF1LG_1RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_---1RD_0RE0LE_1LF1RG_1LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5201_14 : ~halts (TM_from_str "1RB0RC_1LA0LD_---1LD_0LE1LD_1RE1RF_0RB0RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
