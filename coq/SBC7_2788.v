(* SBC7_2788.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2788) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_2788_00 : ~halts (TM_from_str "1RB0LD_1LC1RC_0LG1LD_1LE0RA_1RA1LF_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_0RG1RD_1RE0LA_1LA1RF_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2788_01 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RA0RA_1LE0LB_1RF0LB_1RD0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2788_02 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RA0RA_1LE0RA_1RF0LB_1RD0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2788_03 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RA0RA_1LE1LB_1RF0LB_1RD0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_2788_04 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF0LD_0LE1RG_1RD1LC_0RD1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_2788_05 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LD0LB_1RE0LF_0LF0RA_1LG0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_1RD0RB_1LE0RF_0RF0LA_1RG0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2788_06 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LD0LD_1LE0RF_1LA0LG_1RC1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_1RD0RD_1RE0LF_1RA0RG_1LC1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2788_07 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LE1LA_1RF1RE_0RA0RD_0LC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_2788_08 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE1RA_0LC1LC_0RF1LA_0RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_2788_09 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF0LD_0LE0RD_1LC0RC_1LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2788_10 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF0RD_1LF0RE_1LA---_0LG0RF_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2788_11 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF0RD_1LF0RE_1LF---_0LG0RF_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2788_12 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF0RD_1LF1LE_0RC---_0LG0RF_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2788_13 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF0RD_1LF1RE_0LC---_0LG0RF_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2788_14 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF0RD_1LF1RE_1RC---_0LG0RF_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
