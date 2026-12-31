(* SBC7_13709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13709_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LE1LF_1RB1LA_0LG0RA_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RE1RF_1LB1RA_0RG0LA_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13709_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LE1LF_1RB1LA_0LG0RA_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RE1RF_1LB1RA_0RG0LA_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13709_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LE1LF_1RB1LA_0LG0RA_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RE1RF_1LB1RA_0RG0LA_1LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13709_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA1RD_0RB0LE_0RG1RF_0RG---_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13709_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA1RD_0RB0LE_0RG1RF_0RG---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13709_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA1RD_0RG0LE_0RF1RE_1RC1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13709_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA1RD_0RG0LE_0RG1RF_0RG---_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13709_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0RA_1RE0LE_0RF0RG_1LC1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13709_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0RA_1RE0LE_0RF0RG_1LC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13709_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0RA_1RE0LG_0RF---_0LG1RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13709_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0RA_1RE0LG_0RF---_1LC1RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13709_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0RA_1RE0LG_0RF---_1LC1RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13709_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0RD_1LA0RB_1RF---_1RA0RG_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_13709_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LE0LD_0RC0LC_1RF1RB_1RG---_1RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E B [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13709_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LE0LD_1LA0RA_1RF0LB_0RB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
