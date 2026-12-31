(* BSIM7_16344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44410442683866 ops=21462937 p=12 *)
Lemma bsim_16344_00 : halts (TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC1RA_1LF---_1RB0LG_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21462953). vm_cast_no_check (eq_refl (Some true)). Qed.
