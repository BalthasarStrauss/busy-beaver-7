(* SBC7_4309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4309_00 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RE1LD_0LB0RA_0RF---_1RG0RE_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4309_01 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RF1LD_0LE0LA_1LF0RC_1LA1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LB_1LF1RD_0RE0RA_1RF0LC_1RA1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4309_02 : ~halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1LE---_0RA0LC_1LG0RE_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LC_0RF1LD_1RE---_0LA0RC_1RG0LE_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4309_03 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RA0RD_1LE---_0LF0RB_1LA0RC_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4309_04 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RA0RD_1LE---_0LF0RB_1LA0RC_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4309_05 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RA0RD_1LE---_0LF0RB_1LA0RC_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4309_06 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RF0LD_0LE---_1LA0RC_1RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LC_0LF0RD_0RE---_1RA0LC_1LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_4309_07 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RF0LD_0LE---_1LA0RC_1RG0LB_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LC_0LF0RD_0RE---_1RA0LC_1LG0RB_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4309_08 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RA1RD_1RE0RE_0LF0RC_---1LA_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4309_09 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RF1LD_0LE0LA_1LF0RC_1LA1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LC_1LF1RD_0RE0RA_1RF0LC_1RA1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4309_10 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_0RE0RB_1LF1RA_0LG1LB_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_4309_11 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_0RE0RB_1LF1RA_0LG1LB_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_4309_12 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_0RE0RB_1LF1RA_0LG1LB_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4309_13 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_0RE0RB_1LF1RA_0LG1LB_1RG1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4309_14 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_0RE0RC_1LF1RA_0LG1LB_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
