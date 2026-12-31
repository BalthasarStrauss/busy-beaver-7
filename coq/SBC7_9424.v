(* SBC7_9424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9424_00 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RG_1RE0LE_0RF1RC_1LC0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9424_01 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RG_1RE0LE_0RF1RC_1LC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9424_02 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RG_1RE1RF_0RF---_1LC0LG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9424_03 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RG_1RE1RF_0RF---_1LC1RB_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9424_04 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD1RG_1LE0RB_0LA0RF_---0RD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9424_05 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD1RG_1LE0RB_0LA0RF_---0RD_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9424_06 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD1RG_1LE0RB_0LA0RF_---0RD_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9424_07 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0LF_1LE1RG_0LF0RB_0LA0RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9424_08 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0LF_1LE1RG_0LF0RB_0LA1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_9424_09 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0LF_1LE1RG_0LF0RF_0LA0RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_9424_10 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0LF_1LE1RG_0LF0RF_0LA1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9424_11 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0RB_1LE1RA_0LF0LG_0LA0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9424_12 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0RB_1LE1RA_0LF0LG_0LA0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9424_13 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0RB_1LE1RA_0LF0LG_1RE0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_9424_14 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0RB_1LE1RA_0LF0LG_1RG0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.
