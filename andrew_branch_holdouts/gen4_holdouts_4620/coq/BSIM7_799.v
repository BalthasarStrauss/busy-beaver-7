(* BSIM7_799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140840474418 ops=2143501097 p=12 *)
Lemma bsim_799_00 : halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2143501113). vm_cast_no_check (eq_refl (Some true)). Qed.
