(* SBC7_11108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11108_00 : ~halts (TM_from_str "1RB1RC_1LC0LA_1LD1RD_1RE0LC_0LF0LB_1RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11108_01 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RD0LB_1LC0RE_1RF1RA_0LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11108_02 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RD0LB_1LC0RE_1RF1RC_0LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11108_03 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RE0LD_0RA0LG_0RD0RF_0LA---_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11108_04 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RD0RA_1LE---_1LF1LE_1RC0LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RC_1LD0LA_1RE---_1RF1RE_1LC0RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11108_05 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RD0RA_1LE---_1LF1LE_1RG0LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RC_1LD0LA_1RE---_1RF1RE_1LG0RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_11108_06 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RE1LD_0LB1RD_0RF1RF_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_11108_07 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RE1LD_0LB1RD_0RG1RF_0RA---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11108_08 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RB0RD_1LE1LC_1RF1LA_1RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11108_09 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RD0RD_1RG0LE_1LF---_1LG1LB_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RD_0LD0LD_1LG0RE_1RF---_1RG1RB_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11108_10 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RF1RD_1RG1RE_1LF---_0LD0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11108_11 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RG0LD_1RE0LA_0RF0LE_1LA1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11108_12 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RD0LB_1LC0RE_1RF1RA_0LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11108_13 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RD0LB_1LC0RE_1RF1RC_0LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_11108_14 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RE0LD_0RA1LB_0RA1RF_1RG1RC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [0;1] 15000%N. Qed.
