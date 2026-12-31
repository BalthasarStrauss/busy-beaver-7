(* SBC7_11156.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11156) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11156_00 : ~halts (TM_from_str "1RB1RC_1LC1LB_1RE1LD_0LB0RG_---0RF_0RG1RA_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RB_1LE1RD_0RB0LG_---0LF_0LG1LA_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11156_01 : ~halts (TM_from_str "1RB1RC_1LC1LC_0LF1LD_0LE0RD_1RF1LB_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RC_0RF1RD_0RE0LD_1LF1RB_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_11156_02 : ~halts (TM_from_str "1RB1RC_1LC1LC_0LF1LD_0LE0RD_1RF1LB_0RA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RC_0RF1RD_0RE0LD_1LF1RB_0LA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11156_03 : ~halts (TM_from_str "1RB1RC_1LC1LC_0RE0LD_1RE1LA_0RF0LG_0LA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11156_04 : ~halts (TM_from_str "1RB1RC_1LC1LC_0RE0LD_1RE1LA_0RF0LG_1LA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11156_05 : ~halts (TM_from_str "1RB1RC_1LC1LC_0RF1RD_1RG1RE_1LF---_0LD0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11156_06 : ~halts (TM_from_str "1RB1RC_1LC1LC_0RG0LD_1RE1LA_0RF---_0LA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11156_07 : ~halts (TM_from_str "1RB1RC_1LC1LC_0RG0LD_1RE1LA_0RF---_1LA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11156_08 : ~halts (TM_from_str "1RB1RC_1LC1LC_1LE0RD_0RF0LC_1RF1LA_0LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11156_09 : ~halts (TM_from_str "1RB1RC_1LC1LC_1LE0RD_0RF0LC_1RF1LA_1LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11156_10 : ~halts (TM_from_str "1RB1RC_1LC1LC_1RF1LD_0LE1RE_0LC0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11156_11 : ~halts (TM_from_str "1RB1RC_1LC1LC_1RF1LD_0LE1RE_0LC0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11156_12 : ~halts (TM_from_str "1RB1RC_1LC1LC_1RF1LD_0LE1RE_0LC0RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11156_13 : ~halts (TM_from_str "1RB1RC_1LC1LC_1RF1LD_0LE1RE_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11156_14 : ~halts (TM_from_str "1RB1RC_1LC1LD_0RD0LB_0LF0RE_1RA1RC_0LG---_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
