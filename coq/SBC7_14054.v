(* SBC7_14054.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14054) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14054_00 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RD0LD_1RE0LA_0RB---_0RG0LD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14054_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RE0LD_1LB---_1LG0RF_0RA1LA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14054_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA1LD_0RA0RG_1LB---_0RG1RF_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_14054_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA1LD_0RA1RE_1LB0LG_1RF0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_14054_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA1LD_0RA1RE_1LB1LG_1RF0RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14054_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA1RD_0RB0LC_0LD1LG_1LD0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA1LD_0LB0RC_0RD1RG_1RD0LF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14054_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD1LC_0LE0LB_1RD0RE_1RA0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD1RC_0RE0RB_1LD0LE_1LA0LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14054_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD1LC_0LE0LB_1RD0RE_1RA0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD1RC_0RE0RB_1LD0LE_1LA0LG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14054_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD1LC_0LE0LB_1RD0RE_1RA1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD1RC_0RE0RB_1LD0LE_1LA1LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14054_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_---0RB_1LF0LG_1RD1RA_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14054_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14054_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14054_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14054_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14054_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
