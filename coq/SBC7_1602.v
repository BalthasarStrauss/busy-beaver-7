(* SBC7_1602.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1602) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1602_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_1RG0RF_0RA0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1602_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_1RG0RF_0RA0RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1602_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RF1RE_1RF---_0RB0RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1602_03 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RF1RE_1RF---_1LG0RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1602_04 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE---_0RF0RF_1RG0LC_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_1602_05 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE---_1LA0RF_1RG1RA_0LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_1602_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE---_1LA0RF_1RG1RA_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_1602_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE---_1LA0RF_1RG1RG_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_1602_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LD_0LB1RE_1RF---_0RB0RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_1602_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LD_0LB1RE_1RF---_0RB0RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1602_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LD_0LE0RF_0LF---_1RG1RG_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_1602_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LD_1LE1RF_0RA0RG_1RG---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_1602_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_0RG1RE_1RG0RF_0LA1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_0LG1LE_1LG0LF_0RA1LB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1602_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LD_0RA0RE_1RF---_0RB0RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1602_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LD_0RA0RE_1RF---_0RB0RG_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
