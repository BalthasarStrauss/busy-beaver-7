(* SBC7_18465.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18465) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18465_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_0RG1RF_1RC0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18465_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RB1RF_1RC0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18465_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RB1RF_1RC0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18465_03 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RG1RF_1RC0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18465_04 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RG1RF_1RC0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18465_05 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RG1RF_1RC0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18465_06 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RG1RF_1RC0RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18465_07 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RG1RF_1RC0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18465_08 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RE0LD_1LA1RB_---1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18465_09 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RE0LD_1LA1RD_---1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18465_10 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RE1RA_1LA1RD_---1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18465_11 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE0LD_1LA1LG_1RB0RF_0RG---_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18465_12 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE0LD_1LA1LG_1RB0RF_0RG---_0RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18465_13 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE0LD_1LA1LG_1RB0RF_1RD---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18465_14 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE0LD_1LA1LG_1RB0RF_1RD---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
