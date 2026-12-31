(* SBC7_13738.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13738) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13738_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13738_01 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LD0RA_1RE1LF_0RF---_0LG1RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_0RD0LA_1LE1RF_0LF---_0RG1LG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13738_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE0RA_0RB---_0RF0LA_0LG0RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13738_03 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE0RA_0RB---_0RF1RF_0LG0RD_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13738_04 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE0RA_0RB1RD_1RF0LA_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13738_05 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE0RA_0RB1RG_1RF0LA_0LD0RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13738_06 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE0RA_0RB1RG_1RF0LA_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13738_07 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE0RA_0RB1RG_1RF0LA_0LF1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13738_08 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE0RA_1LC---_1RF1RD_0RB1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13738_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE1RA_1RG1LC_0RF1RB_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13738_10 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE1RA_1RG1LC_0RF1RF_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13738_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LG1LD_1LA1LF_0LF1RE_0LB0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_0RG1RD_1RA1RF_0RF1LE_0RB0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13738_12 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LG1LD_1LA1LF_0LF1RE_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_0RG1RD_1RA1RF_0RF1LE_0RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13738_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RB0LD_0RE0LB_1LA1RF_1RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13738_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RB1RD_1RF0LB_0RF---_1LG1RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
