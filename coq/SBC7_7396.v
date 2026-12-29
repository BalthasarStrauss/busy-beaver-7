(* SBC7_7396.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7396) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7396_00 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0RE_0LE0LB_1RF0LC_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0LE_0RE0RB_1LF0RC_0LG---_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7396_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA0LB_0RF---_1LB1RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LA0RD_1RA0RB_0LF---_1RB1LG_0LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7396_02 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA0LB_0RF0LG_1LB1RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LA0RD_1RA0RB_0LF0RG_1RB1LE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7396_03 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA0LB_0RF0RG_1LB1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LA0RD_1RA0RB_0LF0LG_1RB1LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7396_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA0LB_0RF1LG_1LB1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LA0RD_1RA0RB_0LF1RG_1RB1LE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7396_05 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA0LB_0RF1RG_1LB1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LA0RD_1RA0RB_0LF1LG_1RB1LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7396_06 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA0LG_0RF0RE_1LB1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LA0RD_1RA0RG_0LF0LE_1RB1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7396_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA0LG_0RF0RE_1LG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LA0RD_1RA0RG_0LF0LE_1RG1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7396_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA1RF_0RD---_0RC0RG_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7396_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA1RF_0RD---_0RC0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7396_10 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LG_1LG1RE_0RF---_1RD0LC_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RG_1RG1LE_0LF---_1LD0RC_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7396_11 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LG_1LG1RE_0RF---_1RD0LF_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RG_1RG1LE_0LF---_1LD0RF_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7396_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD1LF_1LA0RE_0LC0RA_1LG---_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD1RF_1RA0LE_0RC0LA_1RG---_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_7396_13 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD---_1LE0RE_1RB0LG_1RD1RC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_0RD---_1RE0LE_1LB0RG_1LD1LC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_7396_14 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD---_1LE0RE_1RB0LG_1RD1RC_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_0RD---_1RE0LE_1LB0RG_1LD1LC_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
