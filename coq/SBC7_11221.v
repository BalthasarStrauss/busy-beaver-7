(* SBC7_11221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_11221_00 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LE0LD_1RE0RB_1RF0RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11221_01 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LF1RD_1LE---_0RG0LB_1RG0LF_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11221_02 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LF1RD_1LE---_0RG0LB_1RG0LF_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11221_03 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD1LB_0LE0RF_1RF0LA_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11221_04 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD1LB_0LE0RF_1RF0LG_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11221_05 : ~halts (TM_from_str "1RB1RD_0LC0RA_1LD1LC_1LE0LB_1RB1RF_1RG1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [1;1;1;0] [1;0;1;0] [1;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11221_06 : ~halts (TM_from_str "1RB1RD_0LC0RA_1LD1LC_1LE0LB_1RB1RF_1RG1RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [1;1;1;0] [1;0;1;0] [1;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11221_07 : ~halts (TM_from_str "1RB1RD_0LC0RA_1LD1LC_1LE0LB_1RB1RF_1RG1RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [1;1;1;0] [1;0;1;0] [1;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11221_08 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RA1LC_1RE0RF_1LE0LD_0LG0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11221_09 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RE1RD_1LE0RB_1RG0LF_1LE1LF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11221_10 : ~halts (TM_from_str "1RB1RD_0LC0RB_0LD1RC_1RF1LE_0LC0LG_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11221_11 : ~halts (TM_from_str "1RB1RD_0LC0RB_0LD1RC_1RF1LE_0LC1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11221_12 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RF1LD_0LE0RC_1LB0RE_1RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11221_13 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RF1LD_0LE0RC_1LB0RE_1RG---_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_11221_14 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RF1LD_0LE1LF_1LB0RE_0RG---_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
