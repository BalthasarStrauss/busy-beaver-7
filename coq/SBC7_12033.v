(* SBC7_12033.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12033) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=000 d1a=0001 *)
Lemma sbc7_12033_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE1LA_---1RC_1LB0RF_0RG0LE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1] [0;0;0] [1;1;1] [0;0;0;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=01 d1a=1 *)
Lemma sbc7_12033_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE1LA_1RA0RB_1RD1LC_0RG0LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=01 d1a=1 *)
Lemma sbc7_12033_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE1LA_1RA0RB_1RD1LC_1LC0LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=01 d1a=1 *)
Lemma sbc7_12033_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE1LA_1RA0RB_1RD1LC_1RG0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12033_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LF1LD_0RB1LE_1LF---_1RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RF1RD_0LB1RE_1RF---_1LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12033_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LF1LD_0RE0LG_1LC0RF_1RA0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RF1RD_0LE0RG_1RC0LF_1LA0RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12033_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LF1LD_0RE1LG_1LC0RF_1RA0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RF1RD_0LE1RG_1RC0LF_1LA0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12033_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_0RF---_0LG0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12033_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_0RF---_0LG0RG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12033_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_0RF---_0LG0RG_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12033_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_1RA---_0LD0RE_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12033_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_1RA---_0LD0RF_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12033_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_1RA---_0LD0RG_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12033_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_1LE0LB_0RF---_0LD0RG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12033_14 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_1LE0LB_0RF---_0LD0RG_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.
