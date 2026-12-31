(* SBC7_14997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RF_1LC1RE_1RB0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RF_1LC1RE_1RB0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14997_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RF_1LC1RE_1RG1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14997_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_0LC1RF_1LC1RE_1RG1RB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_1LC1RA_1RF1RD_0LG1RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_1LC1RG_0RF1RD_0LD1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14997_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_1LE1RA_1LC1RE_0LF0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LE_1RE1RA_1LC1RE_0LF0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE1RA_0LF1LE_---1RB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0RE1RA_0LF---_0LC1RB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14997_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_1RE1LC_0LA1RE_1RG---_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G G B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_1RE1RA_1RF---_0LC1RB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_1LC1RA_1RF1RG_---0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14997_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_1LE1RA_1RF1LE_---0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_14997_14 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1RA_1LE0LA_0LG0LA_1LE---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
