(* SBC7_3999.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3999) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_3999_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LB1LA_0RG0RE_0LF1RD_0RG0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_3999_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LB1LA_0RG0RE_1RA1RD_0RE0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_3999_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LB1LA_0RG0RE_1RA1RD_0RE0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_3999_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LB1LA_0RG0RE_1RA1RD_0RG0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_3999_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LB1LA_1RG0RE_1RA1RD_0RE0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_3999_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LB1LA_1RG0RE_1RA1RD_1RG0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3999_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LC1LA_---1RE_1RC0RG_0LE0RA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RC1RA_---1LE_1LC0LG_0RE0LA_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3999_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RD_1RC0RD_1LA0LE_1LG---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LD_1LC0LD_1RA0RE_1RG---_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3999_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RD_1RG0LB_0RA1LA_1LA---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3999_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RD_1RG0LC_0LF---_1LA0LA_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_3999_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF1LA_0LA0RE_1RA1RD_0RE1LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3999_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF1LD_1RE1LC_0RC0LB_0LD1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RF1RD_1LE1RC_0LC0RB_0RD1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3999_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LG1LA_0RB0RE_1RA0LD_0LA1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3999_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LG1LA_0RB0RE_1RA1LC_0LA1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3999_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA0RD_0RE0LE_1LB1RF_0RB1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
