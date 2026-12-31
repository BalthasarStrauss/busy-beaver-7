(* SBC7_12395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12395_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_1RA0RA_0RE1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12395_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_1RA0RA_0RE1LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12395_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_1RA0RA_0RE1LC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=100 d1a=- *)
Lemma sbc7_12395_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_1LB0RA_0RA0LB_1RA0LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12395_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1RD_1RF1LE_0LA0LD_1RC1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12395_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1RD_1RF1LE_0LA0LD_1RC1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_12395_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RF0LD_0LE1LC_1RC1RC_1RA1LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12395_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RF0LD_0LE1LC_1RF1RC_1RA1LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=- *)
Lemma sbc7_12395_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RG0LD_0LE1LB_1LA---_0RG0LB_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12395_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RG1RD_1RF1LE_0LA0LD_1RC1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12395_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RG1RD_1RF1LE_0LA0LD_1RC1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12395_11 : ~halts (TM_from_str "1RB1RG_1LC0RG_---0LD_1RE0LA_0RF1LB_0LA1RD_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12395_12 : ~halts (TM_from_str "1RB1RG_1LC0RG_---0LD_1RE0LA_0RF1LB_1LG1RD_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12395_13 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF0LD_1LE1LC_1RF0LC_1RA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_0RF0RD_1RE1RC_1LF0RC_1LA0LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12395_14 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF1LD_0RE0RE_0RA0LB_1LE1RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
