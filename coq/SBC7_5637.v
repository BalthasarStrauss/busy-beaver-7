(* SBC7_5637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5637_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_0LE---_1LF1LA_0LC0LE_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA0RD_0RE---_1RF1RA_0RC0RE_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5637_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_0LE---_1LF1LA_0LC0LE_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA0RD_0RE---_1RF1RA_0RC0RE_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5637_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_0LE---_1LF1LA_0LC0LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA0RD_0RE---_1RF1RA_0RC0RE_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_5637_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD0LC_1LB1RE_---0RF_1RA0LG_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5637_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD0RA_0RB1LE_0LF---_1LA0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5637_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD0RD_0RB1LE_0LF---_1LA0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5637_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD0RD_0RB1LE_0LF---_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5637_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1RD_0LG0LE_1LB0LF_1LA---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1LD_0RG0RE_1RB0RF_1RA---_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_5637_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD0LC_1LE0LC_1LF---_1RB0RF_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_5637_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD0RA_0LE0LC_1RF0LG_0RB---_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1RD0LA_0RE0RC_1LF0RG_0LB---_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5637_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LF1RA_1RE1LF_1RC0LG_0RE0LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5637_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA0LD_1LE1RF_0LF0RC_0RB1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5637_12 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1LD_0LE1RE_0RF0LB_1LB1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1LA1RD_0RE1LE_0LF0RB_1RB1LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5637_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1LD_0LE1RE_0RF0LB_1LB1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1LA1RD_0RE1LE_0LF0RB_1RB1LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5637_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LC_0LE0RF_---1LC_1RB1LA_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
