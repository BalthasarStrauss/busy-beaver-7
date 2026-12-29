(* SBC7_5328.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5328) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5328_00 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE0LF_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5328_01 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE0RA_1LC0LG_0LA1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LB0RD_1RE0LA_1RC0RG_0RA1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5328_02 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE0RA_1LC0LG_0LD1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LB0RD_1RE0LA_1RC0RG_0RD1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5328_03 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5328_04 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5328_05 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5328_06 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE1RB_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5328_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB1LD_1LE0LG_0LB0LD_0LA1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LB1RD_1RE0RG_0RB0RD_0RA1LF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5328_08 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB1LD_1LE1LG_0LB0LD_0LA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LB1RD_1RE1RG_0RB0RD_0RA1LF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5328_09 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB1RD_0LF1LE_1RC0LD_1LC1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5328_10 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB1RD_0LF1LE_1RF0LD_1LC1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5328_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LB0RC_0LF0RA_---1LG_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LE0RD_1RB0LC_0RF0LA_---1RG_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5328_12 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LB0RC_0LF0RA_---1LG_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LE0RD_1RB0LC_0RF0LA_---1RG_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5328_13 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE1LD_1RC0LB_1RB0RE_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5328_14 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RF0LD_1LE---_1RB0LG_0RE0RA_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
