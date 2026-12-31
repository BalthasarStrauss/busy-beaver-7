(* SBC7_17294.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17294) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17294_00 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0LD_0LE1LC_1LF1RG_1RA1LF_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17294_01 : ~halts (TM_from_str "1RB1RG_1LC0LA_0LD1RD_0RE1RE_0RF0RD_0RG0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17294_02 : ~halts (TM_from_str "1RB1RG_1LC0LA_0RA0LD_1LE0LF_1LF0RF_0LB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RA_0LA0RD_1RE0RF_1RF0LF_0RB0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17294_03 : ~halts (TM_from_str "1RB1RG_1LC0LA_0RD1RD_1LA0RE_0RF---_1LD1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17294_04 : ~halts (TM_from_str "1RB1RG_1LC0LA_0RF0LD_1LE1RG_1RF0LD_1LG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17294_05 : ~halts (TM_from_str "1RB1RG_1LC0LA_0RF1RD_0RE1RE_0RF0RD_0RG0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17294_06 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LF1RD_0RF0RE_0LF---_1LA0RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17294_07 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LF1RD_0RF1RE_1RF---_1LA0RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_17294_08 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RD0LD_1LB1RE_0RC0RF_1RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17294_09 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RF1LD_0RE1RB_0RF0LB_1LD0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17294_10 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RF1LD_0RE1RB_0RF0LB_1LG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17294_11 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RF1LD_0RE1RB_0RF0LE_0LB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17294_12 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LE1RD_0LE1RD_0RC1LF_---1LG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1RE1LD_0RE1LD_0LC1RF_---1RG_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=111 *)
Lemma sbc7_17294_13 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RF1LD_1RE0LB_1RA1RE_1RA0RF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17294_14 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RE1LD_1LB1LD_0LG0RF_---0RA_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.
