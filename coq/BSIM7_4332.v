(* BSIM7_4332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163066765377270 ops=28750392 p=12 *)
Lemma bsim_4332_00 : halts (TM_from_str "1RB0LG_1LC0RA_1RF1LD_0RE1LA_1LA1LB_0LE0RB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28750408). vm_cast_no_check (eq_refl (Some true)). Qed.
