(* SBC7_6336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6336_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RE0LD_0LB0LG_1LE1RD_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LE0RD_0RB0RG_1RE1LD_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6336_01 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RG1LD_1LE0RC_1LF0LB_1RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LG1RD_1RE0LC_1RF0RB_1LG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6336_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_1LE0LB_1RF1LE_1RB1RG_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_6336_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LA1LD_1RE0LB_0LB0RA_1LB1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0RA1RD_1LE0RB_0RB0LA_1RB1LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6336_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LC_1RE0LF_0RB---_1RD0LA_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0RC_1LE0RF_0LB---_1LD0RA_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6336_05 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LD_1RE1LF_1RA0RD_1LC1RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6336_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0RD_1LA0RE_1RF---_0RB0LF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6336_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0RD_1LA0RE_1RF---_0RB0LF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6336_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0RD_1LA0RE_1RF---_0RB0LF_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_6336_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1RC_1LE0RB_1RA0RF_0RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_6336_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1RC_1LE0RB_1RA0RF_0RA0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_6336_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1RC_1LE0RB_1RE0RF_0RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_6336_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1RC_1LE0RB_1RE0RF_0RA0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6336_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE0LD_0LE---_0RF0LB_1LE1LA_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0RE0RD_0RE---_0LF0RB_1RE1RA_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6336_14 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE0LD_1RC0LB_1RF1LC_0RB---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
