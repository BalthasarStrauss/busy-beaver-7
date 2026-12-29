(* SBC7_2481.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2481) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2481_00 : ~halts (TM_from_str "1RB0LD_0LC0LA_0RE1LA_1RC0LC_1LD1RF_0RG---_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2481_01 : ~halts (TM_from_str "1RB0LD_0LC0LA_0RF0RD_0LE---_1RC1LF_1LG0RG_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_0LF0LD_0RE---_1LC1RF_1RG0LG_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2481_02 : ~halts (TM_from_str "1RB0LD_0LC0LA_1LD0RC_0RE0LF_1LF1RC_1LG---_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_1RD0LC_0LE0RF_1RF1LC_1RG---_1LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2481_03 : ~halts (TM_from_str "1RB0LD_0LC0LA_1LD0RD_0LE1RB_1RF1LG_0RC---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_1RD0LD_0RE1LB_1LF1RG_0LC---_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2481_04 : ~halts (TM_from_str "1RB0LD_0LC0LA_1LF1LA_1RE1LB_0RF---_1LG0RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_1RF1RA_1LE1RB_0LF---_1RG0LG_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2481_05 : ~halts (TM_from_str "1RB0LD_0LC0LB_0RE0LD_1LB0RC_1LF---_1RG0RC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RB_0LE0RD_1RB0LC_1RF---_1LG0LC_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2481_06 : ~halts (TM_from_str "1RB0LD_0LC0LB_0RF1RD_0RE0RG_1LF1RC_0LA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2481_07 : ~halts (TM_from_str "1RB0LD_0LC0LB_0RF1RD_0RE1LG_1LF1RC_0LA0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2481_08 : ~halts (TM_from_str "1RB0LD_0LC0LB_0RF1RD_0RE1RG_1LF1RC_0LA0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_2481_09 : ~halts (TM_from_str "1RB0LD_0LC0LC_0LF0RD_1RE1LB_1LB0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RC_0RF0LD_1LE1RB_1RB0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2481_10 : ~halts (TM_from_str "1RB0LD_0LC0LC_0LF0RD_1RE1LB_1LB0RA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RC_0RF0LD_1LE1RB_1RB0LA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_2481_11 : ~halts (TM_from_str "1RB0LD_0LC0LC_0LF0RD_1RE1LB_1LB0RA_1LD1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RC_0RF0LD_1LE1RB_1RB0LA_1RD1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2481_12 : ~halts (TM_from_str "1RB0LD_0LC0LC_0LF0RD_1RE1LB_1LB0RA_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RC_0RF0LD_1LE1RB_1RB0LA_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2481_13 : ~halts (TM_from_str "1RB0LD_0LC0LC_0RG1RD_0RE1LF_1LF1RC_0LA---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_2481_14 : ~halts (TM_from_str "1RB0LD_0LC0LC_1RF1RD_1LE1RC_0LB0RA_0RG---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.
