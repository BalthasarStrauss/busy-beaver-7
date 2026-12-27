(* BSIM7_4309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31517814426130 ops=24871444 p=12 *)
Lemma bsim_4309_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE0LG_1RF1LC_0LA1LF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24871460). vm_cast_no_check (eq_refl (Some true)). Qed.
