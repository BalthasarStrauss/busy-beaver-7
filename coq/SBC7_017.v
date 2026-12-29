(* SBC7_017.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_017_00 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0RD_1LA1LE_0RF1RG_0RB1RE_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_017_01 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_0LE0LF_1RA1LC_1RG0LD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_017_02 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LF_1RF1LC_1RG1RE_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_017_03 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1RG0RB_1LC0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_017_04 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1RD_1LF0RE_1LF0RC_1LG0LD_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_017_05 : ~halts (TM_from_str "1RB---_1LC1RD_0LE0RB_0RB1LC_1RD1LF_0LG0LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RE0LB_0LB1RC_1LD1RF_0RG0RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_017_06 : ~halts (TM_from_str "1RB---_1LC1RD_0LF0LD_0RE0LG_0LF0RA_1RA1LC_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_017_07 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1LD_0RB0LE_0LF0RF_1RD1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RF1RD_0LB0RE_0RF0LF_1LD1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_017_08 : ~halts (TM_from_str "1RB---_1LC1RD_0RA0LD_0RE1LE_0LF0RG_1RA1LC_0LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_017_09 : ~halts (TM_from_str "1RB---_1LC1RD_1RG0RB_1RE0RC_1LF0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_017_10 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_1LE1LE_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_1RE1RE_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_017_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_1RE1LA_0RB0LC_1RE1LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_1LE1RA_0LB0RC_1LE1RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_017_12 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_1RA1LC_1RF1LG_0RB0RA_0LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_017_13 : ~halts (TM_from_str "1RB---_1LC1RE_1RA1RD_1RC1LE_0RG0LF_0LD1RF_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_017_14 : ~halts (TM_from_str "1RB---_1LC1RE_1RF1LD_0LE0RF_0LC0RG_0RA0RE_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LF1RD_0RE0LF_0RC0LG_0LA0LE_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0] 15000%N. Qed.
