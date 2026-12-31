(* SBC7_11485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11485_00 : ~halts (TM_from_str "1RB1RD_1RC1RE_1RD1RG_1LA1LE_1LG0LF_1LD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_1LD1LG_1RA1RE_1RG0RF_1RD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11485_01 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA0RG_1LE1RC_1RF0LD_0LC0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11485_02 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD---_0RF0LE_1RG1LF_0LE0RG_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11485_03 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD---_1RE0RC_1LB0RA_1RA1LG_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11485_04 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LE_1RG1LC_0RB0LF_0RB---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11485_05 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LE_1RG1LC_0RB1LE_0LC---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11485_06 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LE_1RG1LC_0RB1LE_0LD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11485_07 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LE_1RG1LC_0RB1LF_0LD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11485_08 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LF_1LA1RE_1LC0RA_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11485_09 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LF_1RE0LA_1LC0RA_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11485_10 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LF_1RE1RE_1LC0RA_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11485_11 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LF_1RG1RE_1LB---_1RA1LC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11485_12 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LF_1RG1RE_1LB---_1RA1LC_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11485_13 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LF_1RG1RE_1LB---_1RA1LC_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11485_14 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LF_1RG1RE_1LC---_1RA1LC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
