(* BSIM7_8984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14372304026309 ops=41304310 p=12 *)
Lemma bsim_8984_00 : halts (TM_from_str "1RB0LC_1LA1LD_1LA0LB_1LA0RE_1RC1RF_1RE0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41304326). vm_cast_no_check (eq_refl (Some true)). Qed.
