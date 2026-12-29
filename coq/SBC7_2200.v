(* SBC7_2200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2200_00 : ~halts (TM_from_str "1RB0LC_1LA1RB_1RD1LC_1RE0LB_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2200_01 : ~halts (TM_from_str "1RB0LC_1LA1RC_0LD0LA_1LE0RF_0LB1LB_0RG---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LC_0RD0RA_1RE0LF_0RB1RB_0LG---_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2200_02 : ~halts (TM_from_str "1RB0LC_1LA1RC_0LD0RG_1RE1LD_1RA1RF_1RE0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_2200_03 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1LD_0LE0RF_1RA0RG_0RE0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_2200_04 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD1LD_0LE0RF_1RA1RG_0RE0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=011 d1a=011 *)
Lemma sbc7_2200_05 : ~halts (TM_from_str "1RB0LC_1LA1RC_1LA0RD_1LE1RF_1LC0RF_---1RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2200_06 : ~halts (TM_from_str "1RB0LC_1LA1RC_1LD0LG_1LE1RD_1RD1LF_1LB0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LC_1RD0RG_1RE1LD_1LD1RF_1RB0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2200_07 : ~halts (TM_from_str "1RB0LC_1LA1RC_1LD1LE_0RC0LG_1LA0RF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LC_1RD1RE_0LC0RG_1RA0LF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2200_08 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RA1RD_1RE0RG_---0LF_0LC1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2200_09 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RA1RD_1RE0RG_---0LF_0LC1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2200_10 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LD_0RE0LA_0LA1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2200_11 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LD_0RE0LD_0LA1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2200_12 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LF_1RE1RG_1LA0RC_1LA1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2200_13 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LG_1LE1RD_1RD1LF_1LB0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RG_1RE1LD_1LD1RF_1RB0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2200_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB0LG_1RE1LD_1LD1RF_1RA0RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
