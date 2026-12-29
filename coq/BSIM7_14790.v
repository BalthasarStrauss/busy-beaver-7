(* BSIM7_14790.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136428001640771 ops=24932120 p=12 *)
Lemma bsim_14790_00 : halts (TM_from_str "1RB0LC_1LA0RF_1LD0LA_0LE0RE_1RA0RA_1RD0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24932136). vm_cast_no_check (eq_refl (Some true)). Qed.
