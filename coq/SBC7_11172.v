(* SBC7_11172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11172_00 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LG0LD_1LE1LC_1RF1LF_---1RA_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11172_01 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RF1RD_1LE0LC_1RF0LD_1RA0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11172_02 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_1LC1LB_1LC0RF_1RA1RC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11172_03 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_1LE1LF_0RA0LF_0LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_1LE0RD_1RE1RF_0LA0RF_0RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11172_04 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RF1LD_0RA0LE_0LC1LA_1RD1RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11172_05 : ~halts (TM_from_str "1RB1RC_1RC---_0LC1RD_0RE0RG_1LF0LE_0LA1LF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11172_06 : ~halts (TM_from_str "1RB1RC_1RC---_0LC1RD_1RE0RG_0LF0LF_0LA1LF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11172_07 : ~halts (TM_from_str "1RB1RC_1RC---_0LC1RD_1RE0RG_0LF0LG_0LA1LF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11172_08 : ~halts (TM_from_str "1RB1RC_1RC---_0LD0RE_1RE1LC_0RF0LB_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11172_09 : ~halts (TM_from_str "1RB1RC_1RC---_0LD0RE_1RF1LC_0RF0LB_0RG0LC_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11172_10 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1LD_1LE0LD_0RF0LC_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11172_11 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RG0RF_0LC0RC_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11172_12 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RG0RF_0LC0RC_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11172_13 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RG0RF_0LC0RC_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11172_14 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RG0RF_0LC0RC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
