(* SBC7_1641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1641_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1RE0LF_0LF0RA_1LD1LE_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1641_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1RE0LG_0LF0RA_1LD1LE_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1641_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1RE0LG_0LF0RA_1LD1LE_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1641_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1RE0LG_0LF0RA_1LD1LE_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1641_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1RE0RF_0LF0RA_1LD1LE_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1641_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1RE0RF_0LF0RA_1LD1LE_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1641_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1RE0RF_0LF0RA_1LD1LE_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1641_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1RE0RF_0LF0RA_1LD1LE_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100100 d1=100111 d1a=1 *)
Lemma sbc7_1641_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_---1LD_1RE0LF_1RA0RE_1LA1LF_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;0] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_1641_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_---1LD_1RE1RG_0RF0LF_1RG0LD_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_1641_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_---1RD_1LE1LE_1LF0LD_1RF1RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1641_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_1RE---_1RF1RC_0RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1641_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA1LD_1RE1RG_0RF1RE_1LC0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1641_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0LD_0LE0RG_1LF---_0LG1LB_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD0RD_0RE0LG_1RF---_0RG1RB_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1641_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0LD_0LE0RG_1LF---_1RB1LB_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD0RD_0RE0LG_1RF---_1LB1RB_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.
