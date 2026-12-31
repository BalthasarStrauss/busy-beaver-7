(* SBC7_11348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=001 d1a=- *)
Lemma sbc7_11348_00 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LD0LB_1RE0LB_0LF0RA_0LG1LF_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D D (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [1;0;1] [0;0;1] [0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11348_01 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LF1RB_1RE---_1LF0RF_1RA0LG_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11348_02 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LF1RB_1RE1LG_1LF0RF_1RA0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_11348_03 : ~halts (TM_from_str "1RB1RD_1LC0RE_---0LD_0LE0LF_1RA0LB_1LD0LG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_---0RD_0RE0RF_1LA0RB_1RD0RG_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11348_04 : ~halts (TM_from_str "1RB1RD_1LC0RE_---0RA_1LE0RF_1LF0LD_1RG1RC_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11348_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_---1LD_0LE0RF_1LF0LB_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11348_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LD1RC_1RG1LE_0LC0LF_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11348_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LF0LD_1RE1LC_1RA1RF_1RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11348_08 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LF0LD_1RE1LC_1RA1RF_1RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11348_09 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LF0LD_1RE1LC_1RA1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11348_10 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LF0LD_1RE1LC_1RA1RF_1RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11348_11 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LF0LD_1RE1LC_1RA1RF_1RB1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11348_12 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LF0LD_1RE1LC_1RA1RF_1RB1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11348_13 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LG0LD_1RE0RF_1RA1RG_0LB---_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11348_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LG0LD_1RE0RF_1RA1RG_0LB---_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.
