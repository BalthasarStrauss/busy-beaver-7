(* SBC7_1679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1679_00 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD1LC_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1679_01 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD1LC_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1679_02 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD1LC_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1679_03 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD1LC_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1679_04 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF1RD_0RA1LE_0LC0RD_1RE1LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1679_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RA0LD_1LE---_1RF0LF_0LC0RF_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_0LA0RD_1RE---_1LF0RF_0RC0LF_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011000 d1=011010 d1a=01101 *)
Lemma sbc7_1679_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RA0LD_1LE0RC_1RE0LF_0RD1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1679_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RE0RD_1RF0LE_0RB0LF_1LA1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1679_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RE0RD_1RF1LC_0RB0LF_1LA1RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=- *)
Lemma sbc7_1679_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LD0LC_0LE0RG_1RF0LB_1RA---_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_1679_10 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LD0LC_0RE1LA_1RB1LF_0LG---_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1RD0RC_0LE1RA_1LB1RF_0RG---_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1679_11 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LD0LC_1RE1RF_1LC0RB_---1LA_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1RD0RC_1LE1LF_1RC0LB_---1RA_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_1679_12 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LE1LD_0LB---_0RF1LA_1RG0RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;1;0;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_1679_13 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LE1LD_0LB---_1LF0RF_0RB1RE_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_1679_14 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LE1LD_1RE---_0RF1LA_1RG0RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;1;0;1] (@nil Sym) [0] 15000%N. Qed.
